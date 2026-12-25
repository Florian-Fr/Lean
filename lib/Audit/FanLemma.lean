import TopComb.Simplicial.FanLemma

/-! # Axiom audit of the library: Ky Fan's combinatorial lemma

Checks that the results listed here depend on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/FanLemma.lean`. -/

-- Fan's lemma: the number of positive alternating top simplices is odd.
#check TopComb.CSTriangulation.odd_ncard_posAlternating

/--
info: 'TopComb.CSTriangulation.odd_ncard_posAlternating' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CSTriangulation.odd_ncard_posAlternating

-- As many simplices are negative alternating.
#check TopComb.CSTriangulation.ncard_negAlternating_eq

/--
info: 'TopComb.CSTriangulation.ncard_negAlternating_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CSTriangulation.ncard_negAlternating_eq

-- The bound on the number of labels.
#check TopComb.CSTriangulation.succ_le_of_labels

/--
info: 'TopComb.CSTriangulation.succ_le_of_labels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CSTriangulation.succ_le_of_labels

-- Tucker's lemma for symmetric triangulations of the sphere.
#check TopComb.CSTriangulation.exists_complementary_edge

/--
info: 'TopComb.CSTriangulation.exists_complementary_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CSTriangulation.exists_complementary_edge
