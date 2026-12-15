import TopComb.Index.GIndexJoin

/-! # Axiom audit of the `G`-index of joins and Sarkaria's inequality for the `G`-index

Prints the main results of `Index/GIndexJoin.lean` (Proposition 6.2.4(iii), (vi) of J. Matoušek,
*Using the Borsuk–Ulam Theorem*) and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/GIndexJoin.lean`. -/

-- Joining G-maps through a quotient presentation of a join (Index/GIndexJoin.lean).
#check @TopComb.GIndex.nonempty_equivariantMap_of_joinQuotient

/--
info: 'TopComb.GIndex.nonempty_equivariantMap_of_joinQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.nonempty_equivariantMap_of_joinQuotient

-- Proposition 6.2.4(iii): ind_G (X * Y) ≤ ind_G X + ind_G Y + 1 (Index/GIndexJoin.lean).
#check @TopComb.GIndex.gIndex_quotientJoin_le

/--
info: 'TopComb.GIndex.gIndex_quotientJoin_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.gIndex_quotientJoin_le

-- The same bound for simplicial joins, shifted form (Index/GIndexJoin.lean).
#check @TopComb.GIndex.succ_gIndex_join_le

/--
info: 'TopComb.GIndex.succ_gIndex_join_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.succ_gIndex_join_le

-- Proposition 6.2.4(vi): Sarkaria's inequality for the G-index (Index/GIndexJoin.lean).
#check @TopComb.Sarkaria.succ_gIndex_le_add

/--
info: 'TopComb.Sarkaria.succ_gIndex_le_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Sarkaria.succ_gIndex_le_add
