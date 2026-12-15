import TopComb.Index.PFoldSpaceJoin
import TopComb.Index.PFoldPoints
import TopComb.Index.KneserHypergraphIndex
import TopComb.Tverberg.ManyPartitions

/-! # Axiom audit of the `p`-fold deleted joins, `p`-fold points and many Tverberg partitions

Prints the main results of `Index/PFoldSpaceJoin.lean`, `Index/PFoldPoints.lean`,
`Index/KneserHypergraphIndex.lean` and `Tverberg/ManyPartitions.lean` (Proposition 6.3.2,
Theorem 6.5.1, Theorem 6.7.1, Lemma 6.7.2 and Theorem 6.7.3 of J. Matoušek, *Using the Borsuk–Ulam
Theorem*) and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/PFoldIndex.lean`. -/

-- Proposition 6.3.2, second inequality: the Z_p-map (R^d)^{*p}_Δ → (R^{d+1})^p_Δ
-- (Index/PFoldSpaceJoin.lean).
#check @TopComb.PFoldJoin.toDeletedProduct

/--
info: 'TopComb.PFoldJoin.toDeletedProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PFoldJoin.toDeletedProduct

-- Proposition 6.3.2, second inequality: ind (R^d)^{*p}_Δ ≤ (d+1)(p-1) - 1
-- (Index/PFoldSpaceJoin.lean).
#check @TopComb.PFoldJoin.gIndex_deletedJoin_le

/--
info: 'TopComb.PFoldJoin.gIndex_deletedJoin_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PFoldJoin.gIndex_deletedJoin_le

-- Agreeing test entries from the Z_p-index (Index/PFoldPoints.lean).
#check @TopComb.PFoldPoints.exists_testCoord_eq

/--
info: 'TopComb.PFoldPoints.exists_testCoord_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PFoldPoints.exists_testCoord_eq

-- Theorem 6.7.1 for a finite complex and deletedJoinTwo (Index/PFoldPoints.lean).
#check @TopComb.PFoldPoints.exists_disjoint_eq_of_le_gIndex

/--
info: 'TopComb.PFoldPoints.exists_disjoint_eq_of_le_gIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PFoldPoints.exists_disjoint_eq_of_le_gIndex

-- Theorem 6.7.1 for a complex on [n] and the polyhedron of K^{*p}_{Δ(2)}
-- (Index/PFoldPoints.lean).
#check @TopComb.PFoldPoints.exists_disjoint_eq_of_le_gIndex_polyhedron

/--
info: 'TopComb.PFoldPoints.exists_disjoint_eq_of_le_gIndex_polyhedron' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PFoldPoints.exists_disjoint_eq_of_le_gIndex_polyhedron

-- Index of the r-wise deleted join of a simplex (Index/KneserHypergraphIndex.lean).
#check @TopComb.KneserHypergraph.gIndex_targetCx_le

/--
info: 'TopComb.KneserHypergraph.gIndex_targetCx_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserHypergraph.gIndex_targetCx_le

-- Lemma 6.7.2 (Index/KneserHypergraphIndex.lean).
#check @TopComb.KneserHypergraph.succ_gIndex_complement_le

/--
info: 'TopComb.KneserHypergraph.succ_gIndex_complement_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserHypergraph.succ_gIndex_complement_le

-- The order condition of the second part of Lemma 6.7.2 for Z_q (Index/KneserHypergraphIndex.lean).
#check @TopComb.KneserHypergraph.le_orderOf_zmod

/--
info: 'TopComb.KneserHypergraph.le_orderOf_zmod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserHypergraph.le_orderOf_zmod

-- Theorem 6.7.3 for every r ∈ {2, …, p} (Index/KneserHypergraphIndex.lean).
#check @TopComb.KneserHypergraph.exists_disjoint_eq_of_familyColorable

/--
info: 'TopComb.KneserHypergraph.exists_disjoint_eq_of_familyColorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserHypergraph.exists_disjoint_eq_of_familyColorable

-- Theorem 6.5.1: the number of Tverberg partitions (Tverberg/ManyPartitions.lean).
#check @TopComb.ManyTverberg.many_tverberg_partitions

/--
info: 'TopComb.ManyTverberg.many_tverberg_partitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyTverberg.many_tverberg_partitions

-- Theorem 6.5.1, the double counting of good maximal faces (Tverberg/ManyPartitions.lean).
#check @TopComb.ManyTverberg.le_card_good

/--
info: 'TopComb.ManyTverberg.le_card_good' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyTverberg.le_card_good

-- Index/PFoldPoints.lean: continuity of the test entries (t_i, t_i f(x_i)).
#check @TopComb.PFoldPoints.continuous_testCoord

/--
info: 'TopComb.PFoldPoints.continuous_testCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PFoldPoints.continuous_testCoord

-- Index/KneserHypergraphIndex.lean: G acts freely on the r-wise deleted join of a simplex.
#check @TopComb.KneserHypergraph.isFreeAction_targetCx

/--
info: 'TopComb.KneserHypergraph.isFreeAction_targetCx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserHypergraph.isFreeAction_targetCx

-- Theorem 6.5.1, the cycle complexes are connected (Tverberg/ManyPartitions.lean).
#check @TopComb.ManyTverberg.isConnBelow_cycleCx

/--
info: 'TopComb.ManyTverberg.isConnBelow_cycleCx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyTverberg.isConnBelow_cycleCx

-- Theorem 6.5.1, the joins L of cycle complexes are (N-1)-connected (Tverberg/ManyPartitions.lean).
#check @TopComb.ManyTverberg.isConnBelow_joinCx

/--
info: 'TopComb.ManyTverberg.isConnBelow_joinCx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyTverberg.isConnBelow_joinCx

-- Theorem 6.5.1, a good maximal face in each L (Tverberg/ManyPartitions.lean).
#check @TopComb.ManyTverberg.exists_good_inL

/--
info: 'TopComb.ManyTverberg.exists_good_inL' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyTverberg.exists_good_inL

-- Theorem 6.5.1, at least p good maximal faces in each L (Tverberg/ManyPartitions.lean).
#check @TopComb.ManyTverberg.le_card_good_inL

/--
info: 'TopComb.ManyTverberg.le_card_good_inL' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyTverberg.le_card_good_inL

-- Theorem 6.5.1, each maximal face lies in (p-1)^{N/2} of the L (Tverberg/ManyPartitions.lean).
#check @TopComb.ManyTverberg.card_pairs_mem

/--
info: 'TopComb.ManyTverberg.card_pairs_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyTverberg.card_pairs_mem

-- Theorem 6.5.1, at most p! ordered faces per unordered p-tuple (Tverberg/ManyPartitions.lean).
#check @TopComb.ManyTverberg.card_good_le

/--
info: 'TopComb.ManyTverberg.card_good_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyTverberg.card_good_le
