import TopComb.Connectivity.SpaceJoin

/-! # Axiom audit of the library: the connectivity of joins of topological spaces

Prints the connectivity of the join `X ∗ Y` of arbitrary topological spaces,
`conn (X ∗ Y) ≥ conn X + conn Y + 2` (Proposition 4.4.3 of J. Matoušek, *Using the Borsuk–Ulam
Theorem*, for all spaces), and the results it rests on: simple connectivity from an open cover, the
homology of a product in low degrees and the cone, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/SpaceJoin.lean`. The file imports only the module of
the results it checks, not the root `TopComb`. -/

-- Simple connectivity from an open cover (Connectivity/SimplyConnectedCover.lean).
#check TopComb.simplyConnectedSpace_of_cover

/-- info: 'TopComb.simplyConnectedSpace_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_of_cover

-- The homology of a product of highly connected spaces (Connectivity/ProductHomology.lean).
#check TopComb.singularHomology_map_prod_add

/-- info: 'TopComb.singularHomology_map_prod_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularHomology_map_prod_add

-- A null-homotopic map identifies paths with the same endpoints (Connectivity/SpaceJoinLow.lean).
#check TopComb.homotopic_map_of_homotopy_const

/-- info: 'TopComb.homotopic_map_of_homotopy_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_map_of_homotopy_const

-- The cone over a space is contractible (Connectivity/SpaceJoinLow.lean).
#check TopComb.QuotientJoin.contractibleSpace_cone

/-- info: 'TopComb.QuotientJoin.contractibleSpace_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.contractibleSpace_cone

-- The join of nonempty spaces is path-connected (Connectivity/SpaceJoinLow.lean).
#check TopComb.QuotientJoin.pathConnectedSpace

/-- info: 'TopComb.QuotientJoin.pathConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.pathConnectedSpace

-- The join with a path-connected space is simply connected (Connectivity/SpaceJoinLow.lean).
#check TopComb.QuotientJoin.simplyConnectedSpace_of_left

/-- info: 'TopComb.QuotientJoin.simplyConnectedSpace_of_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.simplyConnectedSpace_of_left

-- The same for the second factor (Connectivity/SpaceJoin.lean).
#check TopComb.QuotientJoin.simplyConnectedSpace_of_right

/-- info: 'TopComb.QuotientJoin.simplyConnectedSpace_of_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.simplyConnectedSpace_of_right

-- The homology of a join vanishes in degrees `2, …, a + b` (Connectivity/SpaceJoin.lean).
#check TopComb.QuotientJoin.isZero_singH_quotientJoin

/-- info: 'TopComb.QuotientJoin.isZero_singH_quotientJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.isZero_singH_quotientJoin

-- Connectivity of the join of two spaces (Connectivity/SpaceJoin.lean).
#check TopComb.isConnBelow_quotientJoin

/-- info: 'TopComb.isConnBelow_quotientJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_quotientJoin

-- The `IsNConnected` form (Connectivity/SpaceJoin.lean).
#check TopComb.isNConnected_quotientJoin

/-- info: 'TopComb.isNConnected_quotientJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_quotientJoin
